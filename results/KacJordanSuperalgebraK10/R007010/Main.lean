import OpenTanuki.Algebra.NaiveBounds
import Catalogue.Properties.KacJordanSuperalgebraK10

/-! Over every field in which `2` is invertible, multiplication in the Kac superalgebra `K_10` has
tensor rank at least its dimension ten. The algebra is unital, so the products with the identity
already give every element, and the values of the product span the whole algebra; no associativity
is used. -/

namespace KacJordanSuperalgebraK10.R007010

open OpenTanuki Catalogue Module

/-- Over every field in which `2` is invertible, multiplication in the Kac superalgebra `K_10` has
tensor rank at least `10`: the Kac Jordan superalgebra `K_10` is unital of dimension ten, so every
element is the product of the identity with itself. -/
theorem main (F : Type*) [Field F] [Invertible (2 : F)] :
    10 ≤ bilinearRank (kacSuperalgebraMultiplication F) := by
  have h := finrank_le_algebraRank_of_isUnital (F := F) (KacJordanSuperalgebraK10.isUnital F)
  rw [finrank_eq_of_basis (KacJordanSuperalgebraK10.basis F)] at h
  exact h

end KacJordanSuperalgebraK10.R007010
