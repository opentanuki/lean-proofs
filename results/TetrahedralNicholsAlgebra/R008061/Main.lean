import OpenTanuki.Algebra.LocalRank
import OpenTanuki.Algebra.NaiveBounds
import Catalogue.Properties.TetrahedralNicholsAlgebra

/-! Over every field `F`, multiplication in the tetrahedral Nichols algebra `𝓑` over `F` has tensor
rank at least `143`. The algebra is local of dimension `72`, so it has exactly one maximal two-sided
ideal, and the Alder-Strassen theorem bounds the rank by `2 n - 1` for an associative algebra of
dimension `n` with one maximal two-sided ideal. -/

namespace TetrahedralNicholsAlgebra.R008061

open OpenTanuki Catalogue Module

/-- Over every field `F`, multiplication in the tetrahedral Nichols algebra `𝓑` over `F` has tensor
rank at least `143`. -/
theorem main (F : Type*) [Field F] :
    2 * 72 - 1 ≤ bilinearRank (tetrahedralNicholsMultiplication F) := by
  have : IsLocalRing (TetrahedralNicholsAlgebra F) := Catalogue.TetrahedralNicholsAlgebra.isLocal F
  have h := algebraRank_alderStrassen_local F (TetrahedralNicholsAlgebra F)
  rw [finrank_eq_of_basis (Catalogue.TetrahedralNicholsAlgebra.basis F)] at h
  exact h

end TetrahedralNicholsAlgebra.R008061
