import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.MetacyclicGroupAlgebras

/-! Over every field, multiplication in `F[G]`, for the metacyclic group `G` of order `m n`, has
tensor rank at least `m n`. The algebra is unital of dimension `m n`, so every element is the
product of the identity with itself, and the values of multiplication span the whole algebra. -/

namespace MetacyclicGroupAlgebras.R006018

open OpenTanuki Catalogue Module

/-- Over every field `F`, multiplication in `F[G]` has tensor rank at least `m n`. -/
theorem main (m n r t : ℕ) [NeZero m] [NeZero n] [Fact ((r : ZMod m) ^ n = 1)] [Fact ((t : ZMod m) *
    r = t)] (F : Type*) [Field F] :
    m * n ≤ bilinearRank (metacyclicGroupAlgebraMultiplication m n r t F) := by
  have h := finrank_le_algebraRank F (MetacyclicGroupAlgebras m n r t F)
  rw [finrank_eq_of_basis (MetacyclicGroupAlgebras.basis m n r t F)] at h
  exact h

end MetacyclicGroupAlgebras.R006018
