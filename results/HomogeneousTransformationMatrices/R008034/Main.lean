import OpenTanuki.Algebra.NaiveBounds
import Catalogue.HomogeneousTransformationMatrices

/-! Over every commutative ring `R` with the strong rank condition, multiplication in the algebra
`T_{3,1}(R)` of homogeneous transformation matrices has tensor rank at most `169`: one product for
each pair of basis elements of the algebra, which has dimension `13`. -/

namespace HomogeneousTransformationMatrices.R008034

open OpenTanuki Catalogue Module

/-- `HomogeneousTransformationMatrices S` is a free `S`-module, with the declared basis. -/
local instance instFree (S : Type*) [CommRing S] : Module.Free S (HomogeneousTransformationMatrices S) :=
  Module.Free.of_basis (Catalogue.HomogeneousTransformationMatrices.basis S)

/-- `HomogeneousTransformationMatrices S` is a finitely generated `S`-module, with the declared basis. -/
local instance instFinite (S : Type*) [CommRing S] : Module.Finite S (HomogeneousTransformationMatrices S) :=
  Module.Finite.of_basis (Catalogue.HomogeneousTransformationMatrices.basis S)

/-- Over every commutative ring `R` with the strong rank condition, multiplication in the algebra
`T_{3,1}(R)` of homogeneous transformation matrices has tensor rank at most `169`. -/
theorem main (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (homogeneousTransformationMultiplication R) ≤ 13 * 13 := by
  have h := algebraRank_le_finrank_mul_finrank (R := R) (A := HomogeneousTransformationMatrices R)
  rw [finrank_eq_of_basis (Catalogue.HomogeneousTransformationMatrices.basis R)] at h
  exact h

end HomogeneousTransformationMatrices.R008034
