import Catalogue.RankHelpers.NonassociativeBounds
import Catalogue.LorentzLieAlgebra

/-! Over every commutative ring with the strong rank condition, the bracket of the Lorentz algebra
`so(3,1)` has tensor rank at most `24`, the number of pairs of basis elements with a nonzero
bracket. The structure constants are images of integers, and `decide` counts the pairs over the
integers. -/

namespace LorentzLieAlgebra.R007063

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, the bracket of the Lorentz
algebra `so(3, 1)` has tensor rank at most `24`, the number of pairs of basis elements whose bracket
is not zero. -/
theorem main (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (lorentzLieBracket R) ≤ 24 := by
  have hT : ∀ a b c, LorentzLieAlgebra.tensor R a b c = (LorentzLieAlgebra.tensor ℤ a b c : R) := fun a b c => by rw [LorentzLieAlgebra.tensor_cast, one_mul]; rfl
  have h := tensorRank_le_card_int_support (LorentzLieAlgebra.tensor R) (LorentzLieAlgebra.tensor ℤ)
    (fun a b c hz => by rw [hT a b c, hz, Int.cast_zero])
  exact le_of_eq_of_le (algebraRank_structAlg (LorentzLieAlgebra.tensor R))
    (h.trans_eq (by decide : _ = 24))

end LorentzLieAlgebra.R007063
