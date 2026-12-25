import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.PauliAlgebra

/-! Over every commutative ring with the strong rank condition, the outer product of the Pauli
algebra `Cl_{3,0}` has tensor rank at most `64`, the square of the dimension: expanding both
arguments in the basis of blades uses one product for each pair of blades. -/

namespace PauliAlgebra.R010028

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, the outer product of the Pauli
algebra `Cl_{3,0}` over `R` has tensor rank at most `64`. -/
theorem main (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (pauliAlgebraOuterProduct R) ≤ 64 := by
  have h := bilinearRank_le_finrank_mul_finrank (pauliAlgebraOuterProduct R)
  rw [finrank_eq_of_basis (PauliAlgebra.basis R)] at h
  exact h.trans_eq (by norm_num)

end PauliAlgebra.R010028
