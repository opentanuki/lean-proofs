import Catalogue.RankHelpers.ResidueFieldTransfer
import Catalogue.CayleyIntegralOctonions

/-! Over the integers, multiplication of the Cayley integral octonions has tensor rank at most `64`: expanding both factors in the
basis `b_0, …, b_7` writes the product with one multiplication for each pair of basis elements. -/

namespace CayleyIntegralOctonions.R009057

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over the integers, multiplication of the Cayley integral octonions has tensor rank
at most `8 · 8 = 64`. -/
theorem main :
    haveI := Module.Free.of_basis CayleyIntegralOctonions.basis.toIntModule
    haveI := Module.Finite.of_basis CayleyIntegralOctonions.basis.toIntModule
    bilinearRank octavianMultiplication ≤ 64 := by
  have := Module.Free.of_basis CayleyIntegralOctonions.basis.toIntModule
  have := Module.Finite.of_basis CayleyIntegralOctonions.basis.toIntModule
  have h := algebraRank_le_finrank_mul_finrank (R := ℤ) (A := CayleyIntegralOctonions)
  rw [finrank_eq_of_basis CayleyIntegralOctonions.basis.toIntModule] at h
  exact h

end CayleyIntegralOctonions.R009057
