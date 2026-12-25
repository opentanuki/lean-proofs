import OpenTanuki.Algebra.NaiveBounds
import Catalogue.Maps.SemigroupAlgebraProducts

/-! Over every field, multiplication in the quandle algebra `F[Dih_n]` of the dihedral quandle has
tensor rank at most the square of the dimension `n` of the algebra: expanding both factors in the
basis writes the map with one product for each pair of basis elements. -/

namespace DihedralQuandleAlgebras.R007032

open OpenTanuki Catalogue Module

/-- Over every field, multiplication in the quandle algebra `F[Dih_n]` of the dihedral quandle has
tensor rank at most `n ^ 2`: one product for each pair of basis elements. -/
theorem main (n : ℕ) [NeZero n] (F : Type*) [Field F] :
    bilinearRank (dihedralQuandleAlgebraMultiplication n F) ≤ n ^ 2 := by
  have h := bilinearRank_le_finrank_mul_finrank (dihedralQuandleAlgebraMultiplication n F)
  rw [finrank_eq_of_basis (DihedralQuandleAlgebras.basis n F)] at h
  exact le_of_le_of_eq h (sq _).symm

end DihedralQuandleAlgebras.R007032
