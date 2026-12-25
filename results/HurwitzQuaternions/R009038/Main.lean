import Catalogue.RankHelpers.ResidueFieldTransfer
import Catalogue.HurwitzQuaternions

/-! Over the integers, multiplication of the Hurwitz quaternions has tensor rank at
least `4`. The ring is unital with the integral basis `1, i, j, h`, `h := (1 + i + j + k)/2`. The
integers do not form a field, so the bound comes from reducing the structure constants to a
residue field: the reduction does not raise the rank, and the reduced algebra is unital of
dimension `4`. -/

namespace HurwitzQuaternions.R009038

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over the integers, Hurwitz quaternion multiplication has tensor rank at least `4`,
the size of the basis `1, i, j, h`, because `1` is an identity. -/
theorem main :
    haveI := Module.Free.of_basis HurwitzQuaternions.basis.toIntModule
    haveI := Module.Finite.of_basis HurwitzQuaternions.basis.toIntModule
    4 ≤ bilinearRank hurwitzQuaternionMultiplication := by
  have := Module.Free.of_basis HurwitzQuaternions.basis.toIntModule
  have := Module.Finite.of_basis HurwitzQuaternions.basis.toIntModule
  exact le_algebraRank_of_left_unit HurwitzQuaternions.basis.toIntModule
    (HurwitzQuaternions.basis 0) (StructAlg.basis_mul_of_tensor (by decide))

end HurwitzQuaternions.R009038
