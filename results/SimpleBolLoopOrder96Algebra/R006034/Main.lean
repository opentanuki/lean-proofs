import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.SimpleBolLoopOrder96Algebra

/-! Over every field, multiplication in `F[B_96]`, for the simple Bol loop `B_96` of order 96, has
tensor rank at least `96`. The algebra is unital of dimension `96`, so every element is the product
of the identity with itself, and the values of multiplication span the whole algebra. -/

namespace SimpleBolLoopOrder96Algebra.R006034

open OpenTanuki Catalogue Module

/-- Over every field `F`, multiplication in `F[B_96]` has tensor rank at least `96`. -/
theorem main (F : Type*) [Field F] :
    96 ≤ bilinearRank (simpleBolLoopAlgebraMultiplication F) := by
  have h := finrank_le_algebraRank F (SimpleBolLoopOrder96Algebra F)
  rw [finrank_eq_of_basis (SimpleBolLoopOrder96Algebra.basis F)] at h
  exact h

end SimpleBolLoopOrder96Algebra.R006034
