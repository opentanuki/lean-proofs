import Catalogue.Maps.ElementarySymmetricPolynomial

/-! Checks of the elementary symmetric polynomial against the record M001464 at sample points,
with values computed outside Lean as sums of products over subsets. -/

namespace Catalogue.Tests.ElementarySymmetricPolynomial

open Catalogue MvPolynomial

example : aeval ![1, 2, 3] (elementarySymmetricPolynomial 3 2 ℤ 0) = (11 : ℤ) := by
  rw [elementarySymmetricPolynomial, aeval_esymm_eq_multiset_esymm]
  decide

example : aeval ![1, 2, 3, 4] (elementarySymmetricPolynomial 4 2 ℤ 0) = (35 : ℤ) := by
  rw [elementarySymmetricPolynomial, aeval_esymm_eq_multiset_esymm]
  decide

example : aeval ![1, 2, 3] (elementarySymmetricPolynomial 3 3 ℤ 0) = (6 : ℤ) := by
  rw [elementarySymmetricPolynomial, aeval_esymm_eq_multiset_esymm]
  decide

example : aeval ![2, 3, 5, 7] (elementarySymmetricPolynomial 4 3 ℤ 0) = (247 : ℤ) := by
  rw [elementarySymmetricPolynomial, aeval_esymm_eq_multiset_esymm]
  decide

example (R : Type*) [CommRing R] : elementarySymmetricPolynomial 3 1 R 0 = X 0 + X 1 + X 2 := by
  rw [elementarySymmetricPolynomial, esymm_one, Fin.sum_univ_three]

end Catalogue.Tests.ElementarySymmetricPolynomial
