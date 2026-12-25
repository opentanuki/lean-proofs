import Catalogue.RankHelpers.NonassociativeBounds
import Catalogue.Se3LieAlgebra

/-! Over every commutative ring with the strong rank condition, the bracket of `se(3)` has tensor
rank at most `18`, the number of pairs of basis elements with a nonzero bracket. The structure
constants are images of integers, and `decide` counts the pairs over the integers. -/

namespace Se3LieAlgebra.R007061

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, the bracket of `se(3)` has
tensor rank at most `18`, the number of pairs of basis elements whose bracket is not zero. -/
theorem main (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (se3LieBracket R) ≤ 18 := by
  have hT : ∀ a b c, Se3LieAlgebra.tensor R a b c = (Se3LieAlgebra.tensor ℤ a b c : R) := fun a b c => by rw [Se3LieAlgebra.tensor_cast, one_mul]; rfl
  have h := tensorRank_le_card_int_support (Se3LieAlgebra.tensor R) (Se3LieAlgebra.tensor ℤ)
    (fun a b c hz => by rw [hT a b c, hz, Int.cast_zero])
  exact le_of_eq_of_le (algebraRank_structAlg (Se3LieAlgebra.tensor R))
    (h.trans_eq (by decide : _ = 18))

end Se3LieAlgebra.R007061
