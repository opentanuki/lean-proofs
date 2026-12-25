import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.PauliAlgebra
import OpenTanuki.Algebra.NaiveBounds

/-! Over every commutative ring with the strong rank condition, the product of the Pauli algebra
`Cl_{3,0}` has tensor rank at most `64`, the square of the dimension: expanding both factors in the
basis of the algebra uses one product for each pair of basis elements. -/

namespace PauliAlgebra.R010026

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, the product of the Pauli algebra
`Cl_{3,0}` over `R` has tensor rank at most `64`. -/
theorem main (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (pauliAlgebraProduct R) ≤ 64 := by
  have h := algebraRank_le_finrank_mul_finrank (R := R) (A := PauliAlgebra R)
  rw [finrank_eq_of_basis (PauliAlgebra.basis R)] at h
  exact h.trans_eq (by norm_num)

end PauliAlgebra.R010026
