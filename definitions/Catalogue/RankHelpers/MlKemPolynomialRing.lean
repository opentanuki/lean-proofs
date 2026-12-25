import Catalogue.MlKemPolynomialRing
import Catalogue.Properties.MlKemPolynomialRing

/-! The ML-KEM polynomial ring `K[X]/(X^256 + 1)` over `K := ℤ/3329ℤ` is a vector space of
dimension `256` over `K`, with the basis `1, X, …, X^255`. This instance gives its multiplication a
tensor rank. -/

namespace OpenTanuki.Phase1

open Catalogue

/-- The ML-KEM ring is a finite-dimensional vector space over `ZMod 3329`. -/
noncomputable instance mlKemPolynomialRing_finite :
    Module.Finite (ZMod 3329) MlKemPolynomialRing :=
  Module.Finite.of_basis MlKemPolynomialRing.basis

end OpenTanuki.Phase1
