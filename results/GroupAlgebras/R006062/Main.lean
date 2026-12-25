import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.GroupAlgebras

/-! Over every field, multiplication in `F[D_N]`, for the dihedral group `D_N` of order `2 N`, has
tensor rank at least `2 N`. The algebra is unital of dimension `2 N`, so every element is the
product of the identity with itself, and the values of multiplication span the whole algebra. -/

namespace GroupAlgebras.R006062

open OpenTanuki Catalogue Module

/-- Over every field `F`, multiplication in `F[D_N]` has tensor rank at least `2 N`. -/
theorem main (N : ℕ) [NeZero N] (F : Type*) [Field F] :
    2 * N ≤ bilinearRank (dihedralGroupAlgebraMultiplication N F) := by
  have h := finrank_le_algebraRank F (DihedralGroupAlgebras N F)
  rw [finrank_eq_of_basis (DihedralGroupAlgebras.basis N F)] at h
  exact h

end GroupAlgebras.R006062
