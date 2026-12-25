import OpenTanuki.Algebra.NaiveBounds
import Catalogue.Properties.JordanSuperalgebrasDt

/-! Over every field in which `2` is invertible, multiplication in the Jordan superalgebra `D_t` has
tensor rank at least its dimension four. The algebra is unital, so the products with the identity
already give every element, and the values of the product span the whole algebra; no associativity
is used. -/

namespace JordanSuperalgebrasDt.R007008

open OpenTanuki Catalogue Module

/-- Over every field in which `2` is invertible, multiplication in the Jordan superalgebra `D_t` has
tensor rank at least `4`: the Jordan superalgebra `D_t` is unital of dimension four, so every
element is the product of the identity with itself. -/
theorem main (F : Type*) [Field F] [Invertible (2 : F)] (t : F) :
    4 ≤ bilinearRank (jordanSuperalgebraDtMultiplication F t) := by
  have h := finrank_le_algebraRank_of_isUnital (F := F) (JordanSuperalgebrasDt.isUnital F t)
  rw [finrank_eq_of_basis (JordanSuperalgebrasDt.basis F t)] at h
  exact h

end JordanSuperalgebrasDt.R007008
