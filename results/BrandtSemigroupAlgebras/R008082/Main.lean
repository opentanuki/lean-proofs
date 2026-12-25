import OpenTanuki.Algebra.NaiveBounds
import Catalogue.Maps.CoordinateProducts

/-! Over every commutative ring with the strong rank condition, the contracted multiplication of the
Brandt semigroup algebra `R[B(G, n)]`, the product of `M_n(R[G])` on the `n² s` coordinates
`x_{i,g,j}` for a group `G` with an enumeration of its `s` elements, has tensor rank at most
`(n² s)²`: one product for each pair of coordinates of the two factors. -/

namespace BrandtSemigroupAlgebras.R008082

open OpenTanuki Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, the contracted multiplication of
`R[B(G, n)]`, for a group `G` with an enumeration `e : G ≃ Fin s`, has tensor rank at most
`(n s n)²`. -/
theorem main (G : Type*) [Group G] {s : ℕ} (e : G ≃ Fin s) (n : ℕ) (R : Type*) [CommRing R]
    [StrongRankCondition R] :
    bilinearRank (brandtSemigroupContractedMultiplication G e n R) ≤ n * s * n * (n * s * n) := by
  have h := bilinearRank_le_finrank_mul_finrank (brandtSemigroupContractedMultiplication G e n R)
  rw [Module.finrank_fin_fun] at h
  exact h

end BrandtSemigroupAlgebras.R008082
