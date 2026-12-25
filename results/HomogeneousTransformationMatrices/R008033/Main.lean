import OpenTanuki.Algebra.NaiveBounds
import Catalogue.Properties.HomogeneousTransformationMatrices

/-! Over every field `F`, multiplication in the algebra `T_{3,1}(F)` of homogeneous transformation
matrices has tensor rank at least `13`. The algebra is unital of dimension `13`, so every element is
the product of the identity with itself, and the values of multiplication span the whole algebra. -/

namespace HomogeneousTransformationMatrices.R008033

open OpenTanuki Catalogue Module

/-- `HomogeneousTransformationMatrices S` is a free `S`-module, with the declared basis. -/
local instance instFree (S : Type*) [CommRing S] : Module.Free S (HomogeneousTransformationMatrices S) :=
  Module.Free.of_basis (Catalogue.HomogeneousTransformationMatrices.basis S)

/-- `HomogeneousTransformationMatrices S` is a finitely generated `S`-module, with the declared basis. -/
local instance instFinite (S : Type*) [CommRing S] : Module.Finite S (HomogeneousTransformationMatrices S) :=
  Module.Finite.of_basis (Catalogue.HomogeneousTransformationMatrices.basis S)

/-- Over every field `F`, multiplication in the algebra `T_{3,1}(F)` of homogeneous transformation
matrices has tensor rank at least `13`. -/
theorem main (F : Type*) [Field F] :
    13 ≤ bilinearRank (homogeneousTransformationMultiplication F) := by
  have h := finrank_le_algebraRank_of_isUnital
    (F := F) (Catalogue.HomogeneousTransformationMatrices.isUnital F)
  rw [finrank_eq_of_basis (Catalogue.HomogeneousTransformationMatrices.basis F)] at h
  exact h

end HomogeneousTransformationMatrices.R008033
