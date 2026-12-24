import Catalogue.UnivariatePolynomialQuotients
import Catalogue.Properties.Support.PolynomialCrypto

/-! The properties of the univariate polynomial quotients `R[x]/(f)` that the record O000395
asserts.

* For every polynomial `f` over a commutative ring `R`, `R[x]/(f)` is a commutative ring, so it is
  unital, associative, and commutative (`isUnital`, `isAssociative`, `isCommutative`).
* Over a field `K`, `K[x]/(f)` is Frobenius for a monic `f` (`isFrobenius`), semisimple for a
  squarefree `f`, that is, an `f` with no repeated irreducible factor (`isSemisimple`), a field for
  an irreducible `f` (`isField`), and local for a power `f = p^k`, `k ≥ 1`, of an irreducible `p`
  (`isLocal`). -/

namespace Catalogue

open Polynomial Properties

namespace UnivariatePolynomialQuotients

/-- `R[x]/(f)` is unital for every commutative ring `R` and every polynomial `f`. -/
theorem isUnital (R : Type*) [CommRing R] (f : R[X]) :
    Properties.IsUnital (UnivariatePolynomialQuotients R f) :=
  isUnital_of_mulOneClass

/-- `R[x]/(f)` is associative for every commutative ring `R` and every polynomial `f`. -/
theorem isAssociative (R : Type*) [CommRing R] (f : R[X]) :
    Properties.IsAssociative (UnivariatePolynomialQuotients R f) :=
  isAssociative_of_semigroup

/-- `R[x]/(f)` is commutative for every commutative ring `R` and every polynomial `f`. -/
theorem isCommutative (R : Type*) [CommRing R] (f : R[X]) :
    Properties.IsCommutative (UnivariatePolynomialQuotients R f) :=
  isCommutative_of_commMagma

/-- `K[x]/(f)` is a Frobenius algebra over `K` for every field `K` and every monic polynomial
`f`. -/
theorem isFrobenius (K : Type*) [Field K] {f : K[X]} (hf : f.Monic) :
    Properties.IsFrobenius K (UnivariatePolynomialQuotients K f) :=
  isFrobenius_adjoinRoot hf

/-- `K[x]/(f)` is semisimple for every field `K` and every squarefree polynomial `f`, that is,
every `f` such that `u^2 ∣ f` forces `u` to be a unit. -/
theorem isSemisimple (K : Type*) [Field K] {f : K[X]} (hf : Squarefree f) :
    Properties.IsSemisimple (UnivariatePolynomialQuotients K f) :=
  isSemisimple_adjoinRoot_of_squarefree hf

/-- `K[x]/(f)` is a field for every field `K` and every irreducible polynomial `f`. -/
theorem isField (K : Type*) [Field K] {f : K[X]} (hf : Irreducible f) :
    Properties.IsField (UnivariatePolynomialQuotients K f) :=
  isField_adjoinRoot hf

/-- `K[x]/(f)` is local for every field `K` and every power `f = p^k`, `k ≥ 1`, of an irreducible
polynomial `p`. -/
theorem isLocal (K : Type*) [Field K] {f p : K[X]} (hp : Irreducible p) {k : ℕ} (hk : 1 ≤ k)
    (hf : f = p ^ k) : Properties.IsLocal (UnivariatePolynomialQuotients K f) := by
  subst hf
  exact isLocal_adjoinRoot_pow hp (by omega)

end UnivariatePolynomialQuotients

end Catalogue
