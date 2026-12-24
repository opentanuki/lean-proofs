import Catalogue.FiniteDimensionalPolynomialQuotients
import Catalogue.Properties.Support.PolynomialCrypto

/-! The properties of the finite-dimensional polynomial quotients `K[x_1, …, x_r]/I` that the
record O000114 asserts. The quotient of a commutative ring by an ideal is a commutative ring, so
it is unital, associative, and commutative (`isUnital`, `isAssociative`, `isCommutative`), for
every ideal `I`. -/

namespace Catalogue

open Properties

namespace FiniteDimensionalPolynomialQuotients

/-- `K[x_1, …, x_r]/I` is unital for every `r`, every field `K`, and every ideal `I`. -/
theorem isUnital (r : ℕ) (K : Type*) [Field K] (I : Ideal (MvPolynomial (Fin r) K)) :
    Properties.IsUnital (FiniteDimensionalPolynomialQuotients r K I) :=
  isUnital_of_mulOneClass

/-- `K[x_1, …, x_r]/I` is associative for every `r`, every field `K`, and every ideal `I`. -/
theorem isAssociative (r : ℕ) (K : Type*) [Field K] (I : Ideal (MvPolynomial (Fin r) K)) :
    Properties.IsAssociative (FiniteDimensionalPolynomialQuotients r K I) :=
  isAssociative_of_semigroup

/-- `K[x_1, …, x_r]/I` is commutative for every `r`, every field `K`, and every ideal `I`. -/
theorem isCommutative (r : ℕ) (K : Type*) [Field K] (I : Ideal (MvPolynomial (Fin r) K)) :
    Properties.IsCommutative (FiniteDimensionalPolynomialQuotients r K I) :=
  isCommutative_of_commMagma

end FiniteDimensionalPolynomialQuotients

end Catalogue
