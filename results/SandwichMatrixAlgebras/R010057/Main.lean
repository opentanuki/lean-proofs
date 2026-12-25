import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.SandwichMatrixAlgebras

/-! Over every commutative ring with the strong rank condition, the multiplication of the sandwich
algebra `M(a, b; P)` has tensor rank at most `(ab)^2`, the square of the dimension: expanding both
arguments in a basis uses one product for each pair of basis elements. -/

namespace SandwichMatrixAlgebras.R010057

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, the multiplication of the
sandwich algebra `M(a, b; P)` over `R` has tensor rank at most `(a * b) ^ 2`. -/
theorem main (a b : ℕ) (R : Type*) [CommRing R] [StrongRankCondition R] (P : Matrix (Fin b) (Fin a) R) :
    bilinearRank (sandwichMatrixMultiplication a b R P) ≤ (a * b) ^ 2 := by
  have h := bilinearRank_le_finrank_mul_finrank (sandwichMatrixMultiplication a b R P)
  rw [finrank_eq_of_basis (SandwichMatrixAlgebras.basis a b R P)] at h
  exact h.trans_eq (sq _).symm

end SandwichMatrixAlgebras.R010057
