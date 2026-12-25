import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.SteinerQuasigroupAlgebras

/-! Over every nonzero commutative ring, multiplication in the Steiner quasigroup algebra, for the
Steiner quasigroup of a Steiner triple system on `v` points, has tensor rank at most `v²`. One
product suffices for each of the `v²` pairs of basis elements. -/

namespace SteinerQuasigroupAlgebras.R006033

open OpenTanuki Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, such as every nonzero
commutative ring, multiplication in the Steiner quasigroup algebra has tensor rank at most `v²`. -/
theorem main {v : ℕ} (t : Structures.SteinerTable v) (R : Type*) [CommRing R] [StrongRankCondition
    R] :
    bilinearRank (steinerQuasigroupAlgebraMultiplication t R) ≤ v ^ 2 := by
  have h := bilinearRank_le_finrank_mul_finrank (steinerQuasigroupAlgebraMultiplication t R)
  rw [finrank_eq_of_basis (SteinerQuasigroupAlgebras.basis t R)] at h
  exact h.trans_eq (by ring)

end SteinerQuasigroupAlgebras.R006033
