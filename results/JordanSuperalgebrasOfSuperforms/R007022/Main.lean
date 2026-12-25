import OpenTanuki.Algebra.NaiveBounds
import Catalogue.Properties.JordanSuperalgebrasOfSuperforms

/-! Over every field, multiplication in the Jordan superalgebra `J(V, f)` of a nondegenerate
superform on a superspace of dimension `m | 2n` has tensor rank at least its dimension `1 + m + 2
n`. The algebra is unital, so the products with the identity already give every element, and the
values of the product span the whole algebra; no associativity is used. -/

namespace JordanSuperalgebrasOfSuperforms.R007022

open OpenTanuki Catalogue Module

/-- Over every field, multiplication in the Jordan superalgebra `J(V, f)` of a nondegenerate
superform on a superspace of dimension `m | 2n` has tensor rank at least `1 + m + 2 * n`: the Jordan
superalgebra `J(V, f)` of a nondegenerate superform on a superspace `V` of dimension `m | 2n` is
unital of dimension `1 + m + 2 n`, so every element is the product of the identity with itself. -/
theorem main (m n : ℕ) (F : Type*) [Field F] :
    1 + m + 2 * n ≤ bilinearRank (superformJordanSuperalgebraMultiplication m n F) := by
  have h := finrank_le_algebraRank_of_isUnital (F := F) (JordanSuperalgebrasOfSuperforms.isUnital m n F)
  rw [finrank_eq_of_basis (JordanSuperalgebrasOfSuperforms.basis m n F)] at h
  exact h

end JordanSuperalgebrasOfSuperforms.R007022
