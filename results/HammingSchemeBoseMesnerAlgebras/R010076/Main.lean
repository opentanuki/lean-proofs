import Catalogue.RankHelpers.ExplicitMaps
import OpenTanuki.Algebra.NaiveBounds
import Catalogue.HammingSchemeBoseMesnerAlgebras
import Catalogue.Properties.HammingSchemeBoseMesnerAlgebras

/-! Over every field, the entrywise (Hadamard) product of the Bose-Mesner algebra of the Hamming
scheme `H(n, q)` has tensor rank at least `n + 1`. The all-ones matrix `A_0 + ·s + A_n` is a unit of
the entrywise product, so its values span the algebra, whose dimension is `n + 1`. -/

namespace HammingSchemeBoseMesnerAlgebras.R010076

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F` and for every alphabet size `q ≥ 2`, the entrywise product of `𝒜(H(n, q))`
over `F` has tensor rank at least `n + 1`: the vector with all coordinates `1`, the all-ones matrix,
is a left unit. -/
theorem main (n q : ℕ) (hq : 2 ≤ q) (F : Type*) [Field F] :
    n + 1 ≤ bilinearRank (hammingBoseMesnerHadamardProduct n q hq F) := by
  have h := finrank_le_bilinearRank_of_left_unit (hammingBoseMesnerHadamardProduct n q hq F)
    (fun _ => 1) fun y => StructAlg.ext fun k => one_mul (y k)
  rw [finrank_eq_of_basis (HammingSchemeBoseMesnerAlgebras.basis n q hq F)] at h
  exact h

end HammingSchemeBoseMesnerAlgebras.R010076
