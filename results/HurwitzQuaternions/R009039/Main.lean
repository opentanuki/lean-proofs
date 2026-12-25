import Catalogue.RankHelpers.ResidueFieldTransfer
import Catalogue.HurwitzQuaternions

/-! Over the integers, multiplication of the Hurwitz quaternions has tensor rank at most `16`: expanding both factors in the
basis `1, i, j, h`, `h := (1 + i + j + k)/2`, writes the product with one multiplication for each pair of basis elements. -/

namespace HurwitzQuaternions.R009039

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over the integers, Hurwitz quaternion multiplication has tensor rank at most
`4 · 4 = 16`. -/
theorem main :
    haveI := Module.Free.of_basis HurwitzQuaternions.basis.toIntModule
    haveI := Module.Finite.of_basis HurwitzQuaternions.basis.toIntModule
    bilinearRank hurwitzQuaternionMultiplication ≤ 16 := by
  have := Module.Free.of_basis HurwitzQuaternions.basis.toIntModule
  have := Module.Finite.of_basis HurwitzQuaternions.basis.toIntModule
  have h := algebraRank_le_finrank_mul_finrank (R := ℤ) (A := HurwitzQuaternions)
  rw [finrank_eq_of_basis HurwitzQuaternions.basis.toIntModule] at h
  exact h

end HurwitzQuaternions.R009039
