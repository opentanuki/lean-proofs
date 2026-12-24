import Catalogue.SplitQuaternions
import Catalogue.Properties.Support.Hypercomplex
import Mathlib.RingTheory.SimpleRing.Matrix

/-! The properties of the split quaternions `ℍ[R, -1, 0, 1]` that the record O000310 asserts.

* The split quaternions are a ring, so they are unital, associative, and alternative over every
  commutative ring (`isUnital`, `isAssociative`, `isAlternative`).
* `ij = k` and `ji = -k`, so they are not commutative when `2 ≠ 0` (`not_isCommutative`), and every
  coordinate of `xy - yx` is a multiple of `2`, so they are commutative when `2 = 0`
  (`isCommutative_of_two_eq_zero`).
* `(1 + j)(1 - j) = 1 - j^2 = 0` (`zero_divisors`), so they are not a division algebra over any
  commutative ring (`not_isDivisionAlgebra`).
* The map `a + bi + cj + dk ↦ [[a + c, -b + d], [b + d, a - c]]` is a ring homomorphism to the
  `2 × 2` matrices (`toMatrix`), bijective when `2` is invertible (`matrixEquiv`), so over a field
  in which `2 ≠ 0` the split quaternions are simple, as the matrix algebra is (`isSimple`). -/

namespace Catalogue

open OpenTanuki Properties Quaternion

namespace SplitQuaternions

/-- The split quaternions are unital, with identity `1`, over every commutative ring. -/
theorem isUnital (R : Type*) [CommRing R] : Properties.IsUnital (SplitQuaternions R) :=
  ⟨⟨1, fun x => ⟨one_mul x, mul_one x⟩⟩⟩

/-- The split quaternions are associative over every commutative ring. -/
theorem isAssociative (R : Type*) [CommRing R] : Properties.IsAssociative (SplitQuaternions R) :=
  isAssociative_iff.2 mul_assoc

/-- The split quaternions are alternative over every commutative ring. -/
theorem isAlternative (R : Type*) [CommRing R] : Properties.IsAlternative (SplitQuaternions R) :=
  (isAssociative R).isAlternative

/-- The split quaternions are not commutative over a commutative ring in which `2 ≠ 0`:
`ij = k` and `ji = -k`. -/
theorem not_isCommutative {R : Type*} [CommRing R] (h2 : (2 : R) ≠ 0) :
    ¬Properties.IsCommutative (SplitQuaternions R) := by
  intro h
  have hk := congrArg QuaternionAlgebra.imK
    (isCommutative_iff.1 h (⟨0, 1, 0, 0⟩ : SplitQuaternions R) ⟨0, 0, 1, 0⟩)
  simp at hk
  exact h2 (by linear_combination hk)

/-- The split quaternions are commutative over a commutative ring in which `2 = 0`. -/
theorem isCommutative_of_two_eq_zero {R : Type*} [CommRing R] (h2 : (2 : R) = 0) :
    Properties.IsCommutative (SplitQuaternions R) := by
  rw [isCommutative_iff]
  intro x y
  ext <;> simp
  · ring
  · linear_combination (x.imK * y.imJ - x.imJ * y.imK) * h2
  · linear_combination (x.imK * y.imI - x.imI * y.imK) * h2
  · linear_combination (x.imI * y.imJ - x.imJ * y.imI) * h2

/-- In the split quaternions over a commutative ring, `(1 + j)(1 - j) = 0`. -/
theorem zero_divisors (R : Type*) [CommRing R] :
    (⟨1, 0, 1, 0⟩ : SplitQuaternions R) * ⟨1, 0, -1, 0⟩ = 0 := by
  ext <;> simp

/-- The split quaternions are not a division algebra over any commutative ring, in particular over
the real numbers. -/
theorem not_isDivisionAlgebra (R : Type*) [CommRing R] :
    ¬Properties.IsDivisionAlgebra (SplitQuaternions R) := by
  intro h
  have : Nontrivial (SplitQuaternions R) := h.1
  have : Nontrivial R := Module.nontrivial R (SplitQuaternions R)
  refine not_isDivisionAlgebra_of_mul_eq_zero (fun h0 => ?_) (fun h0 => ?_) (zero_divisors R) h
  · exact one_ne_zero (congrArg QuaternionAlgebra.re h0)
  · exact one_ne_zero (congrArg QuaternionAlgebra.re h0)

/-- The ring homomorphism `a + bi + cj + dk ↦ [[a + c, -b + d], [b + d, a - c]]` from the split
quaternions to the `2 × 2` matrices, which sends `i`, `j`, and `k` to `[[0, -1], [1, 0]]`,
`[[1, 0], [0, -1]]`, and `[[0, 1], [1, 0]]`. -/
def toMatrix (R : Type*) [CommRing R] : SplitQuaternions R →+* Matrix (Fin 2) (Fin 2) R where
  toFun x := !![x.re + x.imJ, -x.imI + x.imK; x.imI + x.imK, x.re - x.imJ]
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  map_zero' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Over a field `K` in which `2 ≠ 0`, the split quaternions are isomorphic to the `2 × 2`
matrices by `toMatrix`. -/
noncomputable def matrixEquiv {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    SplitQuaternions K ≃+* Matrix (Fin 2) (Fin 2) K :=
  { toMatrix K with
    invFun M := ⟨(M 0 0 + M 1 1) / 2, (M 1 0 - M 0 1) / 2, (M 0 0 - M 1 1) / 2,
      (M 0 1 + M 1 0) / 2⟩
    left_inv x := by
      ext <;> simp [toMatrix] <;> field_simp <;> ring
    right_inv M := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [toMatrix] <;> field_simp <;> ring }

/-- Over a field `K` in which `2 ≠ 0`, the split quaternions are simple. -/
theorem isSimple {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    Properties.IsSimple (SplitQuaternions K) := by
  rw [isSimple_congr (matrixEquiv h2)]
  exact IsSimpleRing.matrix (Fin 2) K

end SplitQuaternions

end Catalogue
