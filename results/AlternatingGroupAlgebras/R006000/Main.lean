import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.AlternatingGroupAlgebras

/-! Over every field, multiplication in `F[A_n]`, for the alternating group `A_n` on `n ≥ 2`
letters, has tensor rank at least `n!/2`. The algebra is unital of dimension `n!/2`, so every
element is the product of the identity with itself, and the values of multiplication span the whole
algebra. -/

namespace AlternatingGroupAlgebras.R006000

open OpenTanuki Catalogue Module

/-- Over every field `F`, multiplication in `F[A_n]`, for `n ≥ 2`, has tensor rank at least `n!/2`.
-/
theorem main (n : ℕ) (hn : 2 ≤ n) (F : Type*) [Field F] :
    n.factorial / 2 ≤ bilinearRank (alternatingGroupAlgebraMultiplication n F) := by
  have h := finrank_le_algebraRank F (AlternatingGroupAlgebras n F)
  rw [finrank_eq_of_basis (AlternatingGroupAlgebras.basis n hn F)] at h
  exact h

end AlternatingGroupAlgebras.R006000
