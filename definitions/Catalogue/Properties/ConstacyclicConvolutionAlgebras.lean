import Catalogue.ConstacyclicConvolutionAlgebras
import Catalogue.Properties.Support.PolynomialCrypto

/-! The properties of the constacyclic convolution algebras `R[x]/(x^n - c)` that the record
O000111 asserts.

* Over every commutative ring `R` and for every unit `c`, `R[x]/(x^n - c)` is a commutative ring,
  so it is unital, associative, and commutative (`isUnital`, `isAssociative`, `isCommutative`).
* Over a field `K` in which `n` is invertible, `x^n - c` is separable, hence squarefree, so
  `K[x]/(x^n - c)` is semisimple (`isSemisimple`).
* Over a field `K` and for `n ≥ 1`, `x^n - c` is monic, so `K[x]/(x^n - c)` is Frobenius
  (`isFrobenius`). -/

namespace Catalogue

open Polynomial Properties

namespace ConstacyclicConvolutionAlgebras

/-- `R[x]/(x^n - c)` is unital for every `n`, every commutative ring `R`, and every unit `c`. -/
theorem isUnital (n : ℕ) (R : Type*) [CommRing R] (c : Rˣ) :
    Properties.IsUnital (ConstacyclicConvolutionAlgebras n R c) :=
  isUnital_of_mulOneClass

/-- `R[x]/(x^n - c)` is associative for every `n`, every commutative ring `R`, and every unit
`c`. -/
theorem isAssociative (n : ℕ) (R : Type*) [CommRing R] (c : Rˣ) :
    Properties.IsAssociative (ConstacyclicConvolutionAlgebras n R c) :=
  isAssociative_of_semigroup

/-- `R[x]/(x^n - c)` is commutative for every `n`, every commutative ring `R`, and every unit
`c`. -/
theorem isCommutative (n : ℕ) (R : Type*) [CommRing R] (c : Rˣ) :
    Properties.IsCommutative (ConstacyclicConvolutionAlgebras n R c) :=
  isCommutative_of_commMagma

/-- `K[x]/(x^n - c)` is semisimple over every field `K` in which `n` is invertible, for every unit
`c`. -/
theorem isSemisimple (n : ℕ) (K : Type*) [Field K] (c : Kˣ) (hn : IsUnit (n : K)) :
    Properties.IsSemisimple (ConstacyclicConvolutionAlgebras n K c) :=
  isSemisimple_adjoinRoot_of_squarefree
    (separable_X_pow_sub_C (c : K) hn.ne_zero c.ne_zero).squarefree

/-- `K[x]/(x^n - c)` is a Frobenius algebra over `K` for `n ≥ 1`, every field `K`, and every unit
`c`. -/
theorem isFrobenius {n : ℕ} (hn : 1 ≤ n) (K : Type*) [Field K] (c : Kˣ) :
    Properties.IsFrobenius K (ConstacyclicConvolutionAlgebras n K c) :=
  isFrobenius_adjoinRoot (monic_X_pow_sub_C _ (by omega))

end ConstacyclicConvolutionAlgebras

end Catalogue
