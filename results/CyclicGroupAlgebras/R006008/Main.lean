import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.CyclicGroupAlgebras

/-! Over every field, multiplication in `F[C_n]`, for the cyclic group `C_n`, has tensor rank at
least `n`. The algebra is unital of dimension `n`, so every element is the product of the identity
with itself, and the values of multiplication span the whole algebra. -/

namespace CyclicGroupAlgebras.R006008

open OpenTanuki Catalogue Module

/-- Over every field `F`, multiplication in `F[C_n]` has tensor rank at least `n`. -/
theorem main (n : ℕ) [NeZero n] (F : Type*) [Field F] :
    n ≤ bilinearRank (cyclicConvolution n F) := by
  have h := finrank_le_algebraRank F (CyclicGroupAlgebras n F)
  rw [finrank_eq_of_basis (CyclicGroupAlgebras.basis n F)] at h
  exact h

end CyclicGroupAlgebras.R006008
