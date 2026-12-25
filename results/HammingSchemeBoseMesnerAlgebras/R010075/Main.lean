import Catalogue.RankHelpers.ExplicitMaps
import OpenTanuki.Algebra.NaiveBounds
import Catalogue.HammingSchemeBoseMesnerAlgebras
import Catalogue.Properties.HammingSchemeBoseMesnerAlgebras

/-! Over every field `F`, the multiplication of the Bose-Mesner algebra of the Hamming scheme
`H(n, q)` has tensor rank at most `(n + 1)^2`, the square of the dimension: expanding both arguments
in a basis uses one product for each pair of basis elements. -/

namespace HammingSchemeBoseMesnerAlgebras.R010075

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, the multiplication of `𝒜(H(n, q))` has tensor rank at most `(n + 1) ^ 2`.
-/
theorem main (n q : ℕ) (hq : 2 ≤ q) (F : Type*) [Field F] :
    bilinearRank (hammingBoseMesnerMultiplication n q hq F) ≤ (n + 1) ^ 2 := by
  have h := bilinearRank_le_finrank_mul_finrank (hammingBoseMesnerMultiplication n q hq F)
  rw [finrank_eq_of_basis (HammingSchemeBoseMesnerAlgebras.basis n q hq F)] at h
  exact h.trans_eq (sq _).symm

end HammingSchemeBoseMesnerAlgebras.R010075
