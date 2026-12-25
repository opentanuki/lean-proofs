import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.ExtraspecialGroupAlgebras

/-! Over every nonzero commutative ring, the commutator `(x, y) ↦ x y - y x` of `R[G]`, for the
extraspecial group `G` of order `p^(2n+1)` and either sign, has tensor rank at most `p^(4n+2)`. One
product suffices for each of the `p^(4n+2)` pairs of basis elements. -/

namespace ExtraspecialGroupAlgebras.R006016

open OpenTanuki Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, such as every nonzero
commutative ring, the commutator `(x, y) ↦ x y - y x` of `R[G]` has tensor rank at most `p^(4n+2)`.
-/
theorem main (p n : ℕ) (minus : Bool) [NeZero p] (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (extraspecialPGroupAlgebraCommutator p n minus R) ≤ p ^ (4 * n + 2) := by
  have h := bilinearRank_le_finrank_mul_finrank (extraspecialPGroupAlgebraCommutator p n minus R)
  rw [finrank_eq_of_basis (ExtraspecialGroupAlgebras.basis p n minus R)] at h
  exact h.trans_eq (by ring)

end ExtraspecialGroupAlgebras.R006016
