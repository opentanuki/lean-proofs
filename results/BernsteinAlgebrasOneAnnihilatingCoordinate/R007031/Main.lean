import OpenTanuki.Algebra.NaiveBounds
import Catalogue.BernsteinAlgebrasOneAnnihilatingCoordinate

/-! Over every field in which `2` is invertible, multiplication in the Bernstein algebra of
dimension `m + 2` with one annihilating Peirce coordinate has tensor rank at most the square of the
dimension `m + 2` of the algebra: expanding both factors in the basis writes the map with one
product for each pair of basis elements. -/

namespace BernsteinAlgebrasOneAnnihilatingCoordinate.R007031

open OpenTanuki Catalogue Module

/-- Over every field in which `2` is invertible, multiplication in the Bernstein algebra of
dimension `m + 2` with one annihilating Peirce coordinate has tensor rank at most `(m + 2) ^ 2`: one
product for each pair of basis elements. -/
theorem main (m : ℕ) (F : Type*) [Field F] [Invertible (2 : F)] (β : Matrix (Fin m) (Fin m) F) :
    bilinearRank (bernsteinAlgebraMultiplication m F β) ≤ (m + 2) ^ 2 := by
  have h := bilinearRank_le_finrank_mul_finrank (bernsteinAlgebraMultiplication m F β)
  rw [finrank_eq_of_basis (BernsteinAlgebrasOneAnnihilatingCoordinate.basis m F β)] at h
  exact le_of_le_of_eq h (sq _).symm

end BernsteinAlgebrasOneAnnihilatingCoordinate.R007031
