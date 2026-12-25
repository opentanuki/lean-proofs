import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.Su2IrreducibleRepresentations

/-! Over every field of characteristic zero, the Clebsch-Gordan tensor of SU(2) for binary forms of
degrees `a`, `b`, and `c` has tensor rank at most `(a+1)(b+1)`, one product for each pair of
monomials of the two inputs. -/

namespace Su2IrreducibleRepresentations.R010133

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `K` of characteristic zero, the Clebsch-Gordan tensor of SU(2) for binary forms
of degrees `a`, `b`, and `c` has tensor rank at most `(a + 1) * (b + 1)`. -/
theorem main (K : Type*) [Field K] [CharZero K] (a b c : ℕ) :
    bilinearRank (su2ClebschGordanTensor K a b c) ≤ (a + 1) * (b + 1) := by
  have h := bilinearRank_le_finrank_mul_finrank (su2ClebschGordanTensor K a b c)
  rwa [finrank_eq_of_basis (Su2IrreducibleRepresentations.basis K a),
    finrank_eq_of_basis (Su2IrreducibleRepresentations.basis K b)] at h

end Su2IrreducibleRepresentations.R010133
