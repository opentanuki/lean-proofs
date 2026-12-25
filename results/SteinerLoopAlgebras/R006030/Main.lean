import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.SteinerLoopAlgebras

/-! Over every field, multiplication in the Steiner loop algebra, for the Steiner loop of a Steiner
triple system on `v` points, has tensor rank at least `v + 1`. The algebra is unital of dimension
`v + 1`, so every element is the product of the identity with itself, and the values of
multiplication span the whole algebra. -/

namespace SteinerLoopAlgebras.R006030

open OpenTanuki Catalogue Module

/-- Over every field `F`, multiplication in the Steiner loop algebra has tensor rank at least
`v + 1`. -/
theorem main {v : ℕ} (t : Structures.SteinerTable v) (F : Type*) [Field F] :
    v + 1 ≤ bilinearRank (steinerLoopAlgebraMultiplication t F) := by
  have h := finrank_le_algebraRank F (SteinerLoopAlgebras t F)
  rw [finrank_eq_of_basis (SteinerLoopAlgebras.basis t F)] at h
  exact h

end SteinerLoopAlgebras.R006030
