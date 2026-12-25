import Catalogue.RankHelpers.ResidueFieldTransfer
import Catalogue.CayleyIntegralOctonions

/-! Over the integers, multiplication of the Cayley integral octonions has tensor rank at
least `8`. The ring is unital with the integral basis `b_0, …, b_7`, `b_0 = 1`. The integers do
not form a field, so the bound comes from reducing the structure constants to a residue field: the
reduction does not raise the rank, and the reduced algebra has the left unit `b_0` and dimension
`8`; no associativity is used. -/

namespace CayleyIntegralOctonions.R009056

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over the integers, multiplication of the Cayley integral octonions has tensor rank
at least `8`, the size of the basis `b_0, …, b_7`, because `b_0` is a left unit. -/
theorem main :
    haveI := Module.Free.of_basis CayleyIntegralOctonions.basis.toIntModule
    haveI := Module.Finite.of_basis CayleyIntegralOctonions.basis.toIntModule
    8 ≤ bilinearRank octavianMultiplication := by
  have := Module.Free.of_basis CayleyIntegralOctonions.basis.toIntModule
  have := Module.Finite.of_basis CayleyIntegralOctonions.basis.toIntModule
  exact le_algebraRank_of_left_unit CayleyIntegralOctonions.basis.toIntModule
    (CayleyIntegralOctonions.basis 0) (StructAlg.basis_mul_of_tensor (by decide))

end CayleyIntegralOctonions.R009056
