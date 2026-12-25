import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.ElementaryAbelian2GroupAlgebras

/-! Over every field, multiplication in `F[C_2^n]`, for the elementary abelian group `C_2^n`, has
tensor rank at least `2^n`. The algebra is unital of dimension `2^n`, so every element is the
product of the identity with itself, and the values of multiplication span the whole algebra. -/

namespace ElementaryAbelianTwoGroupAlgebras.R006010

open OpenTanuki Catalogue Module

/-- Over every field `F`, multiplication in `F[C_2^n]` has tensor rank at least `2^n`. -/
theorem main (n : ℕ) (F : Type*) [Field F] :
    2 ^ n ≤ bilinearRank (dyadicConvolution n F) := by
  have h := finrank_le_algebraRank F (ElementaryAbelian2GroupAlgebras n F)
  rw [finrank_eq_of_basis (ElementaryAbelian2GroupAlgebras.basis n F)] at h
  exact h

end ElementaryAbelianTwoGroupAlgebras.R006010
