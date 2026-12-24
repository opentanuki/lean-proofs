import Catalogue.MlKemPolynomialRing
import Catalogue.Properties.Support.PolynomialCrypto

/-! The properties of the ML-KEM polynomial ring `K[X]/(X^256 + 1)` over the field `K` of integers
modulo `q := 3329` that the record O000382 asserts.

* `K[X]/(X^256 + 1)` is a commutative ring, so it is unital, associative, and commutative
  (`isUnital`, `isAssociative`, `isCommutative`).
* Since `256 · 13 = -1` modulo `q`, the polynomial `X^256 + 1` is coprime to its derivative
  `256 X^255`, so it is separable (`separable`), hence squarefree, and `K[X]/(X^256 + 1)` is
  semisimple (`isSemisimple`).
* With `c := 17^64 = 1729`, a square root of `-1` modulo `q`, `X^256 + 1` is the product of
  `X^128 - c` and `X^128 + c` (`factorization`), neither of which it divides, so
  `K[X]/(X^256 + 1)` is not a field (`not_isField`).
* `X^256 + 1` is monic, so `K[X]/(X^256 + 1)` is Frobenius (`isFrobenius`). -/

namespace Catalogue

open Polynomial Properties

namespace MlKemPolynomialRing

/-- The ring `K[X]/(X^256 + 1)` with `K := ℤ/3329ℤ` is unital. -/
theorem isUnital : Properties.IsUnital MlKemPolynomialRing :=
  isUnital_of_mulOneClass

/-- The ring `K[X]/(X^256 + 1)` with `K := ℤ/3329ℤ` is associative. -/
theorem isAssociative : Properties.IsAssociative MlKemPolynomialRing :=
  isAssociative_of_semigroup

/-- The ring `K[X]/(X^256 + 1)` with `K := ℤ/3329ℤ` is commutative. -/
theorem isCommutative : Properties.IsCommutative MlKemPolynomialRing :=
  isCommutative_of_commMagma

/-- `3329` is prime. -/
theorem prime_q : Nat.Prime 3329 := by norm_num

/-- Over `K := ℤ/3329ℤ`, the polynomial `X^256 + 1` is separable:
`(X^256 + 1) + 13 X · 256 X^255 = 1`, since `256 · 13 = -1` in `K`. -/
theorem separable : (X ^ 256 + 1 : (ZMod 3329)[X]).Separable := by
  have hc : (C 13 * C ((256 : ℕ) : ZMod 3329) : (ZMod 3329)[X]) = -1 := by
    rw [← map_mul, show (13 * ((256 : ℕ) : ZMod 3329)) = -1 by decide +kernel,
      map_neg, map_one]
  refine ⟨1, C 13 * X, ?_⟩
  rw [derivative_add, derivative_X_pow, derivative_one, add_zero,
    show (256 - 1 : ℕ) = 255 from rfl]
  linear_combination X ^ 256 * hc

/-- Over `K := ℤ/3329ℤ`, `X^256 + 1 = (X^128 - c)(X^128 + c)` for `c := 1729`, which satisfies
`c^2 = -1`. -/
theorem factorization :
    (X ^ 256 + 1 : (ZMod 3329)[X]) = (X ^ 128 - C 1729) * (X ^ 128 + C 1729) := by
  have hc : (C 1729 * C 1729 : (ZMod 3329)[X]) = -1 := by
    rw [← map_mul, show (1729 * 1729 : ZMod 3329) = -1 by decide +kernel, map_neg, map_one]
  linear_combination hc

/-- The ring `K[X]/(X^256 + 1)` with `K := ℤ/3329ℤ` is not a field. -/
theorem not_isField : ¬Properties.IsField MlKemPolynomialRing := by
  have : Fact (1 < 3329) := ⟨by norm_num⟩
  have hmonic : (X ^ 256 + 1 : (ZMod 3329)[X]).Monic := by monicity!
  have hdeg : (X ^ 256 + 1 : (ZMod 3329)[X]).natDegree = 256 := by compute_degree!
  have hsub : (X ^ 128 - C 1729 : (ZMod 3329)[X]).natDegree = 128 := by compute_degree!
  have hadd : (X ^ 128 + C 1729 : (ZMod 3329)[X]).natDegree = 128 := by compute_degree!
  refine not_isField_adjoinRoot factorization (fun h => ?_) (fun h => ?_)
  · exact adjoinRoot_mk_ne_zero hmonic (ne_zero_of_natDegree_gt (n := 0) (by omega)) (by omega)
      (AdjoinRoot.mk_eq_zero.2 h)
  · exact adjoinRoot_mk_ne_zero hmonic (ne_zero_of_natDegree_gt (n := 0) (by omega)) (by omega)
      (AdjoinRoot.mk_eq_zero.2 h)

/-- The ring `K[X]/(X^256 + 1)` with `K := ℤ/3329ℤ` is semisimple. -/
theorem isSemisimple : Properties.IsSemisimple MlKemPolynomialRing := by
  have := Fact.mk prime_q
  exact isSemisimple_adjoinRoot_of_squarefree separable.squarefree

/-- The integers modulo the prime `3329` form a field. -/
instance fact_prime_q : Fact (Nat.Prime 3329) :=
  ⟨prime_q⟩

/-- The ring `K[X]/(X^256 + 1)` with `K := ℤ/3329ℤ` is a Frobenius algebra over `K`. -/
theorem isFrobenius : Properties.IsFrobenius (ZMod 3329) MlKemPolynomialRing :=
  isFrobenius_adjoinRoot (by monicity!)

end MlKemPolynomialRing

end Catalogue
