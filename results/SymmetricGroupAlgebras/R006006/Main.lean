import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.SymmetricGroupAlgebras

/-! Over every field, multiplication in `F[S_n]`, for the symmetric group `S_n`, has tensor rank at
least `n!`. The algebra is unital of dimension `n!`, so every element is the product of the identity
with itself, and the values of multiplication span the whole algebra. -/

namespace SymmetricGroupAlgebras.R006006

open OpenTanuki Catalogue Module

/-- Over every field `F`, multiplication in `F[S_n]` has tensor rank at least `n!`. -/
theorem main (n : ℕ) (F : Type*) [Field F] :
    n.factorial ≤ bilinearRank (symmetricGroupAlgebraMultiplication n F) := by
  have h := finrank_le_algebraRank F (SymmetricGroupAlgebras n F)
  rw [finrank_eq_of_basis (SymmetricGroupAlgebras.basis n F)] at h
  exact h

end SymmetricGroupAlgebras.R006006
