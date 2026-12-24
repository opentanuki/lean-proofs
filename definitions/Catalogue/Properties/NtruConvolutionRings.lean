import Catalogue.NtruConvolutionRings
import Catalogue.Properties.Support.PolynomialCrypto

/-! The properties of the NTRU convolution rings `R[x]/(x^n - 1)` over `R := ℤ/qℤ` that the
record O000384 asserts: `R[x]/(x^n - 1)` is a commutative ring, so it is unital, associative, and
commutative (`isUnital`, `isAssociative`, `isCommutative`), for all `n` and `q`. -/

namespace Catalogue

open Properties

namespace NtruConvolutionRings

/-- `R[x]/(x^n - 1)` with `R := ℤ/qℤ` is unital for all `n` and `q`. -/
theorem isUnital (n q : ℕ) : Properties.IsUnital (NtruConvolutionRings n q) :=
  isUnital_of_mulOneClass

/-- `R[x]/(x^n - 1)` with `R := ℤ/qℤ` is associative for all `n` and `q`. -/
theorem isAssociative (n q : ℕ) : Properties.IsAssociative (NtruConvolutionRings n q) :=
  isAssociative_of_semigroup

/-- `R[x]/(x^n - 1)` with `R := ℤ/qℤ` is commutative for all `n` and `q`. -/
theorem isCommutative (n q : ℕ) : Properties.IsCommutative (NtruConvolutionRings n q) :=
  isCommutative_of_commMagma

end NtruConvolutionRings

end Catalogue
