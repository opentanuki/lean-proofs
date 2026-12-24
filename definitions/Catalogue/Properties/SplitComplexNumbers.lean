import Catalogue.SplitComplexNumbers
import Catalogue.Properties.Support.Hypercomplex

/-! The properties of the split-complex numbers `R[j]/(j^2 - 1)` that the record O000306
asserts.

* The split-complex numbers are a commutative ring, so they are unital, associative, and
  commutative over every commutative ring (`isUnital`, `isAssociative`, `isCommutative`).
* `(1 + j)(1 - j) = 1 - j^2 = 0` (`zero_divisors`), so they are not a division algebra over any
  commutative ring (`not_isDivisionAlgebra`).
* Over a field in which `2 ≠ 0`, `(a + bj)^2 = 0` forces `a = b = 0`, so they are reduced and
  therefore semisimple (`isSemisimple`); over a field in which `2 = 0`, `(1 + j)^2 = 2 + 2j = 0`,
  so they are not semisimple (`not_isSemisimple`). -/

namespace Catalogue

open OpenTanuki Properties Polynomial

namespace SplitComplexNumbers

/-- The split-complex numbers are unital, with identity `1`, over every commutative ring. -/
theorem isUnital (R : Type*) [CommRing R] : Properties.IsUnital (SplitComplexNumbers R) :=
  ⟨⟨1, fun x => ⟨one_mul x, mul_one x⟩⟩⟩

/-- The split-complex numbers are associative over every commutative ring. -/
theorem isAssociative (R : Type*) [CommRing R] :
    Properties.IsAssociative (SplitComplexNumbers R) :=
  isAssociative_iff.2 mul_assoc

/-- The split-complex numbers are commutative over every commutative ring. -/
theorem isCommutative (R : Type*) [CommRing R] :
    Properties.IsCommutative (SplitComplexNumbers R) :=
  isCommutative_iff.2 mul_comm

/-- The class `j` of `X` satisfies `j j = 1`. -/
theorem root_mul_root (R : Type*) [CommRing R] :
    AdjoinRoot.root (X ^ 2 - 1 : R[X]) * AdjoinRoot.root (X ^ 2 - 1 : R[X]) =
      AdjoinRoot.of (X ^ 2 - 1 : R[X]) 1 := by
  have h := AdjoinRoot.eval₂_root (X ^ 2 - 1 : R[X])
  simp only [eval₂_sub, eval₂_X_pow, eval₂_one] at h
  rw [map_one]
  linear_combination h

/-- The polynomial `X ^ 2 - 1` has degree at most `2`. -/
private theorem hdeg (R : Type*) [CommRing R] : (X ^ 2 - 1 : R[X]).degree ≤ 2 := by
  compute_degree!

/-- The polynomial `X ^ 2 - 1` has coefficient `1` at `X^2`. -/
private theorem hcoeff (R : Type*) [CommRing R] : (X ^ 2 - 1 : R[X]).coeff 2 = 1 := by
  simp [coeff_one]

/-- In the split-complex numbers, `(1 + j)(1 - j) = 0`. -/
theorem zero_divisors (R : Type*) [CommRing R] :
    (1 + AdjoinRoot.root (X ^ 2 - 1 : R[X])) * (1 - AdjoinRoot.root (X ^ 2 - 1 : R[X])) = 0 := by
  have h := root_mul_root R
  rw [map_one] at h
  linear_combination -h

/-- The split-complex numbers are not a division algebra over any commutative ring, in particular
over the real numbers. -/
theorem not_isDivisionAlgebra (R : Type*) [CommRing R] :
    ¬Properties.IsDivisionAlgebra (SplitComplexNumbers R) := by
  intro h
  have : Nontrivial (SplitComplexNumbers R) := h.1
  have : Nontrivial R := Module.nontrivial R (SplitComplexNumbers R)
  have e1 : (1 + AdjoinRoot.root (X ^ 2 - 1 : R[X])) = AdjoinRoot.of (X ^ 2 - 1 : R[X]) 1 +
      AdjoinRoot.of (X ^ 2 - 1 : R[X]) 1 * AdjoinRoot.root (X ^ 2 - 1 : R[X]) := by
    rw [map_one, one_mul]
  have e2 : (1 - AdjoinRoot.root (X ^ 2 - 1 : R[X])) = AdjoinRoot.of (X ^ 2 - 1 : R[X]) 1 +
      AdjoinRoot.of (X ^ 2 - 1 : R[X]) (-1) * AdjoinRoot.root (X ^ 2 - 1 : R[X]) := by
    rw [map_one, map_neg, map_one]
    ring
  refine not_isDivisionAlgebra_of_mul_eq_zero ?_ ?_ (zero_divisors R) h
  · rw [e1, Ne, AdjoinRootTwo.add_mul_root_eq_zero (hdeg R) (hcoeff R)]
    exact fun h => one_ne_zero h.1
  · rw [e2, Ne, AdjoinRootTwo.add_mul_root_eq_zero (hdeg R) (hcoeff R)]
    exact fun h => one_ne_zero h.1

/-- Over a field `K` in which `2 ≠ 0`, the split-complex numbers are semisimple. -/
theorem isSemisimple {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    Properties.IsSemisimple (SplitComplexNumbers K) := by
  have : Module.Finite K (SplitComplexNumbers K) :=
    Module.Finite.of_basis (SplitComplexNumbers.basis K)
  exact isSemisimple_of_mul_self_eq_zero K fun x hx =>
    AdjoinRootTwo.eq_zero_of_mul_self_eq_zero (hdeg K) (hcoeff K) h2 one_ne_zero (root_mul_root K)
      x hx

/-- Over a field `K` in which `2 = 0`, the split-complex numbers are not semisimple:
`(1 + j)^2 = 0`. -/
theorem not_isSemisimple {K : Type*} [Field K] (h2 : (2 : K) = 0) :
    ¬Properties.IsSemisimple (SplitComplexNumbers K) := by
  refine not_isSemisimple_of_mul_self_eq_zero
    (x := AdjoinRoot.of (X ^ 2 - 1 : K[X]) 1 + AdjoinRoot.of (X ^ 2 - 1 : K[X]) 1 *
      AdjoinRoot.root (X ^ 2 - 1 : K[X])) ?_ ?_
  · rw [Ne, AdjoinRootTwo.add_mul_root_eq_zero (hdeg K) (hcoeff K)]
    exact fun h => one_ne_zero h.1
  · have h2' : (2 : SplitComplexNumbers K) = 0 := by
      rw [← map_ofNat (AdjoinRoot.of (X ^ 2 - 1 : K[X])) 2, h2, map_zero]
    have hr := root_mul_root K
    rw [map_one] at hr ⊢
    linear_combination hr + (1 + AdjoinRoot.root (X ^ 2 - 1 : K[X])) * h2'

end SplitComplexNumbers

end Catalogue
