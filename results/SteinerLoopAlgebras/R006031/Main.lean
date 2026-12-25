import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.SteinerLoopAlgebras

/-! Over every nonzero commutative ring, multiplication in the Steiner loop algebra, for the Steiner
loop of a Steiner triple system on `v` points, has tensor rank at most `(v + 1)²`. One product
suffices for each of the `(v + 1)²` pairs of basis elements. -/

namespace SteinerLoopAlgebras.R006031

open OpenTanuki Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, such as every nonzero
commutative ring, multiplication in the Steiner loop algebra has tensor rank at most `(v + 1)²`. -/
theorem main {v : ℕ} (t : Structures.SteinerTable v) (R : Type*) [CommRing R] [StrongRankCondition
    R] :
    bilinearRank (steinerLoopAlgebraMultiplication t R) ≤ (v + 1) ^ 2 := by
  have h := bilinearRank_le_finrank_mul_finrank (steinerLoopAlgebraMultiplication t R)
  rw [finrank_eq_of_basis (SteinerLoopAlgebras.basis t R)] at h
  exact h.trans_eq (by ring)

end SteinerLoopAlgebras.R006031
