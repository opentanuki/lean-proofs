import Catalogue.RankHelpers.ExplicitMaps
import OpenTanuki.Algebra.NaiveBounds
import Catalogue.RankHelpers.MlKemPolynomialRing
/-! The multiplication of two NTT representations of ML-KEM, over the field with `3329` elements,
has tensor rank at most `65536 = 256^2`, the product of the dimensions of its two inputs. -/

namespace MlKemPolynomialRing.R010081

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over `ZMod 3329`, the ML-KEM multiplication in the NTT domain has tensor rank at most `65536`.
-/
theorem main : bilinearRank mlKemNttDomainMultiplication ≤ 65536 :=
  bilinearRank_pi_le_mul mlKemNttDomainMultiplication

end MlKemPolynomialRing.R010081
