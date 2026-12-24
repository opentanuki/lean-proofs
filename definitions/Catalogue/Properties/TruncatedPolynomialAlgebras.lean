import Catalogue.TruncatedPolynomialAlgebras
import Catalogue.Properties.Support.PolynomialCrypto

/-! The properties of the truncated polynomial algebras `R[x]/(x^n)` that the record O000110
asserts.

* Over every commutative ring `R`, `R[x]/(x^n)` is a commutative ring, so it is unital,
  associative, and commutative (`isUnital`, `isAssociative`, `isCommutative`).
* Over a field `K`, `K[x]/(x^n)` is local for `n ≥ 1` (`isLocal`), since `x` is irreducible, and
  Frobenius for every `n` (`isFrobenius`), with the coefficient of `x^(n - 1)` as linear form.
* Over a field, `K[x]/(x^n)` is semisimple for `n ≤ 1` (`isSemisimple`), since `x^n` is then
  squarefree, and over every nontrivial commutative ring it is not semisimple for `n ≥ 2`
  (`not_isSemisimple`), since the class of `x` is a nonzero nilpotent element. -/

namespace Catalogue

open Polynomial Properties

namespace TruncatedPolynomialAlgebras

/-- `R[x]/(x^n)` is unital for every `n` and every commutative ring `R`. -/
theorem isUnital (n : ℕ) (R : Type*) [CommRing R] :
    Properties.IsUnital (TruncatedPolynomialAlgebras n R) :=
  isUnital_of_mulOneClass

/-- `R[x]/(x^n)` is associative for every `n` and every commutative ring `R`. -/
theorem isAssociative (n : ℕ) (R : Type*) [CommRing R] :
    Properties.IsAssociative (TruncatedPolynomialAlgebras n R) :=
  isAssociative_of_semigroup

/-- `R[x]/(x^n)` is commutative for every `n` and every commutative ring `R`. -/
theorem isCommutative (n : ℕ) (R : Type*) [CommRing R] :
    Properties.IsCommutative (TruncatedPolynomialAlgebras n R) :=
  isCommutative_of_commMagma

/-- `K[x]/(x^n)` is local for `n ≥ 1` over every field `K`. -/
theorem isLocal {n : ℕ} (hn : 1 ≤ n) (K : Type*) [Field K] :
    Properties.IsLocal (TruncatedPolynomialAlgebras n K) :=
  isLocal_adjoinRoot_X_pow hn

/-- `K[x]/(x^n)` is a Frobenius algebra over `K` for every `n` and every field `K`. -/
theorem isFrobenius (n : ℕ) (K : Type*) [Field K] :
    Properties.IsFrobenius K (TruncatedPolynomialAlgebras n K) :=
  isFrobenius_adjoinRoot (monic_X_pow n)

/-- `K[x]/(x^n)` is semisimple for `n ≤ 1` over every field `K`. -/
theorem isSemisimple {n : ℕ} (hn : n ≤ 1) (K : Type*) [Field K] :
    Properties.IsSemisimple (TruncatedPolynomialAlgebras n K) := by
  refine isSemisimple_adjoinRoot_of_squarefree ?_
  interval_cases n
  · rw [pow_zero]
    exact squarefree_one
  · rw [pow_one]
    exact irreducible_X.squarefree

/-- `R[x]/(x^n)` is not semisimple for `n ≥ 2` over every nontrivial commutative ring `R`, such as
a field. -/
theorem not_isSemisimple {n : ℕ} (hn : 2 ≤ n) (R : Type*) [CommRing R] [Nontrivial R] :
    ¬Properties.IsSemisimple (TruncatedPolynomialAlgebras n R) :=
  not_isSemisimple_adjoinRoot_X_pow hn

end TruncatedPolynomialAlgebras

end Catalogue
