import OpenTanuki.Algebra.NaiveBounds
import OpenTanuki.Algebra.LocalRank
import Catalogue.Properties.HyperDualNumbers

/-! Over every field `F`, multiplication of the hyper-dual numbers
`F[ε₁, ε₂]/(ε₁^2, ε₂^2)` has tensor rank at least `7`. The algebra is local of dimension `4`, with
the maximal ideal spanned by `ε₁, ε₂, ε₁ε₂`, and a local algebra of dimension `n` has
multiplication rank at least `2 n - 1` by the Alder–Strassen bound. -/

namespace HyperDualNumbers.R009040

open OpenTanuki Catalogue Module

/-- Over every field `F`, hyper-dual multiplication, the product of a local algebra of
dimension `4`, has tensor rank at least `7`. -/
theorem main (F : Type*) [Field F] :
    7 ≤ bilinearRank (hyperDualMultiplication F) := by
  have : IsLocalRing (HyperDualNumbers F) := HyperDualNumbers.isLocal F
  have h := algebraRank_alderStrassen_local F (HyperDualNumbers F)
  rw [finrank_eq_of_basis (HyperDualNumbers.basis F)] at h
  exact h

end HyperDualNumbers.R009040
