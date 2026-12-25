import Catalogue.RankHelpers.ExplicitMaps
import OpenTanuki.Algebra.NaiveBounds
import Catalogue.HammingSchemeBoseMesnerAlgebras
import Catalogue.Properties.HammingSchemeBoseMesnerAlgebras

/-! Over every field, the multiplication of the Bose-Mesner algebra of the Hamming scheme `H(n, q)`
has tensor rank at least `n + 1`. The identity matrix `A_0` is a unit of the algebra, which has the
basis `A_0, \ldots, A_n` of distance matrices, so the values of the product span it. -/

namespace HammingSchemeBoseMesnerAlgebras.R010074

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F` and for every alphabet size `q ≥ 2`, the multiplication of the Bose-Mesner
algebra `𝒜(H(n, q))` over `F` has tensor rank at least `n + 1`. -/
theorem main (n q : ℕ) (hq : 2 ≤ q) (F : Type*) [Field F] :
    n + 1 ≤ bilinearRank (hammingBoseMesnerMultiplication n q hq F) := by
  have h := finrank_le_algebraRank_of_isUnital (F := F)
    (HammingSchemeBoseMesnerAlgebras.isUnital n q hq F)
  rw [finrank_eq_of_basis (HammingSchemeBoseMesnerAlgebras.basis n q hq F)] at h
  exact h

end HammingSchemeBoseMesnerAlgebras.R010074
