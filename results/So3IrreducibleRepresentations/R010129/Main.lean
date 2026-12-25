import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.So3IrreducibleRepresentations

/-! Over every field of characteristic zero, the Clebsch-Gordan tensor `V_l × V_m \to V_k` of the
irreducible representations of SO(3) has tensor rank at most `(2l+1)(2m+1)`: expanding both
arguments in the bases of real solid harmonics uses one product for each pair of basis vectors. -/

namespace So3IrreducibleRepresentations.R010129

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `K` of characteristic zero, the Clebsch-Gordan tensor `V_l × V_m → V_k` of
SO(3) has tensor rank at most `(2 * l + 1) * (2 * m + 1)`. -/
theorem main (K : Type*) [Field K] [CharZero K] (l m k : ℕ) :
    bilinearRank (so3ClebschGordanTensor K l m k) ≤ (2 * l + 1) * (2 * m + 1) := by
  have h := bilinearRank_le_finrank_mul_finrank (so3ClebschGordanTensor K l m k)
  rwa [finrank_eq_of_basis (So3IrreducibleRepresentations.basis K l),
    finrank_eq_of_basis (So3IrreducibleRepresentations.basis K m)] at h

end So3IrreducibleRepresentations.R010129
